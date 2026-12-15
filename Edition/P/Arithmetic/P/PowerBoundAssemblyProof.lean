/- Reading edition
Combines auxiliary bounds on growth, fibres and spectra to prove the power bound step for
a weighted copy family and positive tolerance.
-/

import P.Arithmetic.H.HeightInequalityFramework

namespace ArithmeticCore.ValuedFunctionFields.Height

open scoped Classical

theorem power_bound_step_holds : SlopeSublinearGrowthStep := by
  intro hA hBAux hNLe hFAux hMFBound hSSpec hSAux L Ω F _ _ _ _ _ _ t hb hg C ε hε
  obtain ⟨hka, hpos⟩ := hSAux L Ω F t hb hg C
  set c : ℕ := max 2 ⌈(1 + |C.la|) / ε⌉₊
  have hTwoLeC : (2 : ℕ) ≤ c := le_max_left _ _
  have hLaLeEpsC : 1 + |C.la| ≤ ε * c := by
    have h1 : (1 + |C.la|) / ε ≤ (c : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hε] at h1
    linarith
  obtain ⟨s, hs, hs0, hSProp⟩ := hSSpec L Ω F t hb hg C (c : ℤ) (by exact_mod_cast hTwoLeC)
  have hvs : -vectorDegree (C.ν c) s ≤ ε * c := by
    have hg1 : (1 : ℝ) ≤ ((genus2 Ω F : ℝ) - 1) := by
      have : (2 : ℝ) ≤ genus2 Ω F := by exact_mod_cast hg
      linarith
    have hc1 : (3 : ℝ) ≤ 2 * (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ c := by exact_mod_cast hTwoLeC
      linarith
    have hD : (1 : ℝ) ≤ (2 * (c : ℝ) - 1) * ((genus2 Ω F : ℝ) - 1) := by nlinarith
    have hk : 0 ≤ (c : ℝ) * ((c : ℝ) - 1) / 2 * C.twelveLambdaSubMeanDelta := by
      have : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
      positivity
    push_cast at hSProp
    have hla : -|C.la| ≤ C.la := neg_abs_le _
    nlinarith [abs_nonneg C.la]
  obtain ⟨E, hE, -, hmul⟩ := hMFBound L Ω F t hb hg C c (by exact_mod_cast hTwoLeC) s hs hs0
  obtain ⟨cF, n₀, hFBound⟩ := hFAux L Ω F t hb hg C 0 (fun x h hh => hpos x h hh) E hE
  have hNuProp : ∀ n ≥ (2 : ℤ), HasGaloisOrthonormalBasis (C.ν n) (C.X.R n 0) := fun n hn => (hBAux L Ω F t hb hg C n hn).1
  have mono : ∀ n ≥ (2 : ℤ), ∀ a a', a ≤ a' → IsSlopeBounded (C.ν n) (C.X.R n 0) a → IsSlopeBounded (C.ν n) (C.X.R n 0) a' :=
    fun n hn a a' h => (hNLe L Ω t hb F (C.ν n) (C.X.R n 0) a (hNuProp n hn)).2.1 a' h
  have ex : ∀ m : ℕ, ∃ a, IsSlopeBounded (C.ν (2 + m)) (C.X.R (2 + m) 0) a := fun m =>
    (hA.degree L Ω t hb F F F).bounded _ _ (hNuProp _ (by omega))
  choose a ha using ex
  set K : ℕ := (max 2 n₀ + c - 2).toNat
  set B : ℝ := ∑ m ∈ Finset.range K, |a m - ε * (2 + m)|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B + |cF| + |vectorDegree (C.ν c) s|, ?_⟩
  have key : ∀ m : ℕ, IsSlopeBounded (C.ν (2 + m)) (C.X.R (2 + m) 0)
      (ε * ((2 + m : ℤ) : ℝ) + (B + |cF| + |vectorDegree (C.ν c) s|)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    by_cases hm : m < K
    · refine mono _ (by omega) _ _ ?_ (ha m)
      have h1 : a m - ε * (2 + m) ≤ B :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun m => |a m - ε * (2 + m)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hm))
      push_cast
      linarith [abs_nonneg cF, abs_nonneg (vectorDegree (C.ν c) s)]
    · have hCLeM : c ≤ m := by omega
      have hn₀ : n₀ ≤ 2 + (m :    ℤ) := by omega
      have h1 := ih (m - c) (by   omega)
      have h2 := (hmul (2 + ((m   - c : ℕ) : ℤ)) (by omega)).2 _ h1
      have heq : (c : ℤ) + (2     + ((m - c : ℕ) : ℤ)) = 2 + m := by omega
      rw [heq] at h2
      have hCastSum : ((2 + ((m -  c : ℕ) : ℤ) : ℤ) : ℝ) + c = ((2 + m : ℤ) : ℝ) := by
        exact_mod_cast (show (2   + ((m - c : ℕ) : ℤ)) + c = 2 + m by omega)
      have hnn : (0 : ℝ) ≤ ((2    + ((m - c : ℕ) : ℤ) : ℤ) : ℝ) := by positivity
      have h3 := (hFBound _ hn₀).2 le_rfl _ ?_ h2
      · refine mono _ (by omega)  _ _ ?_ h3
        rw [← hCastSum]
        nlinarith
      · have := le_abs_self cF
        have := le_abs_self (vectorDegree (C.ν c) s)
        nlinarith
  intro n hn
  have h := key (n - 2).toNat
  rwa [show (2 : ℤ) + ((n - 2).toNat : ℤ) = n by omega] at h

end ArithmeticCore.ValuedFunctionFields.Height
