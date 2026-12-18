/- Reading edition
Assumes a recursive descent step. Starting from a state with no auxiliary variables, each step
either gives the exceptional alternative or lowers the remaining index set. A recursive bound on
accumulated growth keeps the height coefficient controlled until the exceptional bound for
independent coordinates follows.
The name `hIndexJ` is an iterated lift hypothesis, with no index pair. The name `FieldInequalityAt`
states no inequality. The lemma name `initial_state_height_conductor_bound2` proves a field
inequality statement for the initial state, with no height or conductor bound.
-/

module
public import P.Vojta.Q.QuantitativeDescentImplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
open StatementData NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private lemma three_mul_add_three_le_growth (hG : Good G) (b : ℕ) : 3 * b + 3 ≤ G b :=
  calc 3 * b + 3 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma iterate_le_iterate_of_le (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun b ↦ show b ≤ G b by have := three_mul_add_three_le_growth hG b; omega) h b

private lemma add_le_next_iterate (hG : Good G) {x y n b : ℕ} (hx : x ≤ G^[n] b)
    (hy : y ≤ G^[n] b) : x + y ≤ G^[n + 1] b := by
  rw [Function.iterate_succ_apply']
  have := three_mul_add_three_le_growth hG (G^[n] b)
  omega

private def descentBound (G : ℕ → ℕ) (E d : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => G (E + d + descentBound G E d s)

private lemma descent_bound_pos (hG : Good G) (E d s : ℕ) : 0 < descentBound G E d s := by
  cases s with
  | zero => exact Nat.one_pos
  | succ s =>
    change 0 < G (E + d + descentBound G E d s)
    have := three_mul_add_three_le_growth hG (E + d + descentBound G E d s)
    omega

private lemma descent_bound_mono (hG : Good G) (E d : ℕ) : Monotone (descentBound G E d) :=
  monotone_nat_of_le_succ fun s ↦ show descentBound G E d s ≤ G (E + d + descentBound G E d s) by
    have := three_mul_add_three_le_growth hG (E + d + descentBound G E d s)
    omega

private lemma descent_bound_add_le_iterate (hG : Good G) {E d B N : ℕ} (hE : E + d + 1 ≤ G^[N] B) (s : ℕ) :
    E + d + descentBound G E d s ≤ G^[N + 2 * s] B := by
  induction s with
  | zero => simpa [descentBound] using hE
  | succ s ih =>
    have h₁ : G (E + d + descentBound G E d s) ≤ G^[N + 2 * s + 1] B := by
      rw [Function.iterate_succ_apply']
      exact hG.1 ih
    have h₂ : E + d ≤ G^[N + 2 * s + 1] B :=
      (Nat.le_add_right _ _).trans (ih.trans (iterate_le_iterate_of_le hG (by omega) B))
    rw [show N + 2 * (s + 1) = N + 2 * s + 1 + 1 by ring]
    exact add_le_next_iterate hG h₂ h₁

private lemma descent_bound_le_lift {G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {K g d : ℕ} (hK : K ≤ g) :
    descentBound G (G^[K + 1] g) d (K + 1) ≤ G' (g + d) := by
  have hG := hIndexJ.1
  have h₀ := three_mul_add_three_le_growth hG (g + d)
  have h₁ : G^[K + 1] g ≤ G^[K + 1] (g + d) := hG.1.iterate _ (Nat.le_add_right g d)
  have h₂ : G (g + d) ≤ G^[K + 1] (g + d) := iterate_le_iterate_of_le hG (by omega : 1 ≤ K + 1) _
  have hE : G^[K + 1] g + d + 1 ≤ G^[K + 1 + 1] (g + d) := by
    rw [add_assoc]
    exact add_le_next_iterate hG h₁ (by omega)
  have h₃ : G (g + d) ≤ G^[99] (g + d) := iterate_le_iterate_of_le hG (by norm_num : 1 ≤ 99) _
  calc descentBound G (G^[K + 1] g) d (K + 1)
      = G (G^[K + 1] g + d + descentBound G (G^[K + 1] g) d K) := rfl
    _ ≤ G (G^[K + 1 + 1 + 2 * K] (g + d)) := hG.1 (descent_bound_add_le_iterate hG hE K)
    _ = G^[K + 1 + 1 + 2 * K + 1] (g + d) := (Function.iterate_succ_apply' G _ _).symm
    _ ≤ G^[G^[99] (g + d)] (g + d) := iterate_le_iterate_of_le hG (by omega) _
    _ ≤ G' (g + d) := hIndexJ.2 _

private lemma bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : Exceptional2 e t) (he : e ≤ e') : Exceptional2 e' t := by
  obtain ⟨H, h₀, hb, hz⟩ := h
  exact ⟨H, h₀, bounded_mono hb he, hz⟩

private lemma tangent_control_mono {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g a : ℕ} (h : IsExceptionalPoint g x v) (hga : g ≤ a) :
    IsExceptionalPoint a x v := by
  obtain ⟨α, β, hα, hβ, hlt⟩ := h
  refine ⟨α, β, hα, hβ, lt_of_le_of_lt ?_ hlt⟩
  have hsum : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ ↦ zero_le_logHeight₁ (x l)
  gcongr

private def initialState2 (σ : Type) [Fintype σ] : SumProductState σ where
  γ := Empty
  U := ∅
  H := Empty.elim
  T := Finset.univ
  R := fun _ ↦ 0

private lemma initial_state_size (σ : Type) [Fintype σ] (g : ℕ) : (initialState2 σ).Size2 g :=
  ⟨(Fintype.card_eq_zero_iff.mpr ⟨nofun⟩).trans_le (Nat.zero_le g), nofun,
    fun _ ↦ by simp [initialState2, Bounded2]⟩

private lemma initial_state_height_conductor_bound2 {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (initialState2 σ).FieldInequalityAt Empty.elim t :=
  ⟨⟨nofun, fun _ _ _ ↦ funext nofun⟩,
    ⟨fun i hi ↦ absurd (Finset.mem_univ i) hi,
      fun _ hWitness _ ↦ funext fun l ↦ hWitness l (Finset.mem_univ l)⟩⟩

theorem tangent_exception_of_recursive_step : TangentExceptionOfRecursiveStep := by
  intro G G' hIndexJ level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx hExceptionalPoint hHeightBound
  have hG := hIndexJ.1
  obtain ⟨K, hK⟩ : ∃ K, Fintype.card σ = K := ⟨_, rfl⟩
  have hKLe : K ≤ g := by
    have : Fintype.card (σ ⊕ ν) = Fintype.card σ + Fintype.card ν := Fintype.card_sum
    omega
  obtain ⟨E, hE⟩ : ∃ E, G^[K + 1] g = E := ⟨_, rfl⟩
  have hELe : E ≤ G' g := by
    have h₁ := three_mul_add_three_le_growth hG g
    have h₂ : G g ≤ G^[99] g := iterate_le_iterate_of_le hG (by norm_num : 1 ≤ 99) g
    rw [← hE]
    exact (iterate_le_iterate_of_le hG (by omega : K + 1 ≤ G^[99] g) g).trans (hIndexJ.2 g)
  have hLogNonneg : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hsucc : ∀ s, descentBound G E (finrank ℚ F) (s + 1) =
      G (E + finrank ℚ F + descentBound G E (finrank ℚ F) s) := fun _ ↦ rfl
  have hpos := descent_bound_pos hG E (finrank ℚ F)
  have hmono := descent_bound_mono hG E (finrank ℚ F)
  have htop : descentBound G E (finrank ℚ F) (K + 1) ≤ G' (g + finrank ℚ F) := by
    rw [← hE]
    exact descent_bound_le_lift hIndexJ hKLe
  generalize descentBound G E (finrank ℚ F) = m at hsucc hpos hmono htop
  have step : ∀ s a (S : SumProductState σ) (c : S.γ → F), s ≤ K → g ≤ a → G^[s + 1] a ≤ E → S.Size2 a →
      S.FieldInequalityAt c (x ∘ .inl) → (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional2 (G' g) (x ∘ .inl) ∨ ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G a) ∧
        S'.FieldInequalityAt c' (x ∘ .inl) ∧ (∀ j, (m s : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧
        S'.T.card < S.T.card := by
    intro s a S c hs hga hIterateLeE hS hc hCoeffBound
    rw [hsucc] at hCoeffBound
    have hm : (0 : ℝ) < m s := by exact_mod_cast hpos s
    have hALe : a ≤ E := (iterate_le_iterate_of_le hG (Nat.zero_le _) a).trans hIterateLeE
    have hr : (1 : ℝ) ≤ ((E + finrank ℚ F + m s : ℕ) : ℝ) * (1 / m s) := by
      rw [mul_one_div, one_le_div hm]
      exact_mod_cast Nat.le_add_left _ _
    have hdisc : (G (E + finrank ℚ F + m s) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        ∑ l, ht (x l) := by
      refine (mul_le_mul_of_nonneg_right ?_ hLogNonneg).trans hHeightBound
      rw [← hsucc]
      exact_mod_cast (hmono (by omega : s + 1 ≤ K + 1)).trans htop
    rcases level a σ ν ρ S (by omega) (fun i ↦ bounded_mono (hρ i) hga) hS F
        (E + finrank ℚ F + m s) (1 / m s) (by omega) hr x v c hx hc (tangent_control_mono hExceptionalPoint hga)
        hdisc hCoeffBound with h | ⟨S', c', hS', hc', hCoeffBoundNext, hT⟩
    · exact .inl (exceptional_mono h
        ((iterate_le_iterate_of_le hG (by omega : 1 ≤ s + 1) a).trans (hIterateLeE.trans hELe)))
    · refine .inr ⟨S', c', hS', hc', fun j ↦ ?_, hT⟩
      calc (m s : ℝ) * ht (c' j) ≤ m s * (1 / m s * ∑ l, ht (x l)) := by gcongr; exact hCoeffBoundNext j
        _ = ∑ l, ht (x l) := by field_simp
  have key : ∀ s a (S : SumProductState σ) (c : S.γ → F), S.T.card ≤ s → s ≤ K → g ≤ a →
      G^[s + 1] a ≤ E → S.Size2 a → S.FieldInequalityAt c (x ∘ .inl) →
      (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) → Exceptional2 (G' g) (x ∘ .inl) := by
    intro s
    induction s with
    | zero =>
      intro a S c hT hs hga hIterateLeE hS hc hCoeffBound
      obtain h | ⟨S', c', -, -, -, hT'⟩ := step 0 a S c hs hga hIterateLeE hS hc hCoeffBound
      · exact h
      · omega
    | succ s ih =>
      intro a S c hT hs hga hIterateLeE hS hc hCoeffBound
      obtain h | ⟨S', c', hS', hc', hCoeffBoundNext, hT'⟩ := step (s + 1) a S c hs hga hIterateLeE hS hc hCoeffBound
      · exact h
      rw [Function.iterate_succ_apply] at hIterateLeE
      have := three_mul_add_three_le_growth hG a
      exact ih (G a) S' c' (by omega) (by omega) (by omega) hIterateLeE hS' hc' hCoeffBoundNext
  exact key K g (initialState2 σ) Empty.elim (by rw [← hK]; exact Finset.card_le_univ _) le_rfl
    le_rfl hE.le (initial_state_size σ g) (initial_state_height_conductor_bound2 _) nofun

end ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
