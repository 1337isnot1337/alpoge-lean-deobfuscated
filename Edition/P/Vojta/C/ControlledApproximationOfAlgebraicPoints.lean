/- Reading edition
Combines a polynomial search hypothesis with a smooth witness hypothesis. Induction on
the number of missing equations produces controlled approximations of algebraic points,
with tolerance proportional to height plus one. Names `polynomialSize3`, `IsAdmissible9`
and `evalPartialDeriv2` are shared archive names. `hLast16` carries two meanings here:
the last component of admissible coordinates, and a linear independence fact.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.Vojta.I.IntegerPolynomialComplexity

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.TangentFrame Module NumberField Coordinates4 MvPolynomial
open scoped Classical

namespace ControlledApproximation2

theorem comp {F : Type} [Field F] [Algebra F Qbar] {s r r' : ℕ} {b : Fin s → Qbar}
    {u : Fin r' → Fin s → Qbar} {η : ℝ} (h : AdmissibleCoords F b u η) (σ : Fin r → Fin r') : AdmissibleCoords F b (fun a => u (σ a)) η where
  hEquivariant γ i j e a := h.hEquivariant γ i j e (σ a)
  inf τ a := h.inf τ (σ a)
  fin v hWitness p hp hl := by
    obtain ⟨⟨ρ, c, h1, h2, h3⟩, h4, h5, hLast16⟩ := h.fin v hWitness p hp hl
    exact ⟨⟨fun a => ρ (σ a), c, fun a => h1 _, h2, fun a => h3 _⟩, fun a => h4 _, fun a => h5 _, fun a => hLast16 _⟩

theorem exists_point_expansion_with_height_bound (hC : TangentFrame.CoordinateConditions) (d s : ℕ) (ε : ℝ) (x y : ℕ → ℕ) (hMonoX : Monotone x)
    (hD : ∀ (n : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)), (∀ p ∈ A, polynomialSize3 p ≤ x n) →
      ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ k, ∀ p ∈ Z k, polynomialSize3 p ≤ y n) ∧
        ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → Qbar, PointBounds2 F b →
          ∃ (r : ℕ) (u : Fin r → Fin s → Qbar), IsAdmissible9 b u A Z ∧ AdmissibleCoords F b u (ε * (ht b + 1)))
    (hV : ∀ (k : ℕ) (q : MvPolynomial (Fin k) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin k) ℤ),
      (∀ n, polynomialSize3 q ≤ y n → ∀ q' ∈ Y, polynomialSize3 q' ≤ x (n + 1)) ∧
        ∀ b : Fin k → Qbar, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ evalPartialDeriv2 b q' ≠ 0) (k : ℕ) : ∀ n, n + k = s →
    ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, polynomialSize3 (p j) ≤ x n) →
      ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ P, ∀ j, polynomialSize3 (p.2 j) ≤ x s) ∧
      ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → Qbar, PointBounds2 F b → ∀ p ∈ Q, (∀ j, aeval b (p j) = 0) →
        LinearIndependent Qbar (fun j => evalPartialDeriv2 b (p j)) →
        ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → Qbar), IsRegularLocalData p.2 b u ∧ AdmissibleCoords F b u (ε * (ht b + 1)) := by
  have im : ∀ n ≤ s, ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, polynomialSize3 (p j) ≤ x n) →
      ∀ p ∈ (Q.image fun p => ⟨n, p⟩ : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ)), ∀ j, polynomialSize3 (p.2 j) ≤ x s := by
    intro n hn Q hQ p hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
    exact fun j => (hQ p' hp' j).trans (hMonoX hn)
  induction k with
  | zero =>
    intro n hn Q hQ
    refine ⟨Q.image fun p => ⟨n, p⟩, im n (by omega) Q hQ, fun F _ _ _ _ b _ p hp h0 hi =>
      ⟨⟨n, p⟩, Finset.mem_image_of_mem _ hp, 0, Fin.elim0,
      ⟨hn, linearIndependent_empty_type, hi, fun j => ⟨h0 j, fun a => a.elim0⟩⟩, fun _ _ _ _ a => a.elim0,
      fun _ a => a.elim0, fun v _ _ _ _ => ⟨⟨Fin.elim0, 0, fun a => a.elim0, fun _ => by simp, fun a => a.elim0⟩,
        fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩⟩⟩
  | succ k ih =>
    intro n hn Q hQ
    obtain ⟨Z, hZNoZero, hZc, H⟩ := hD n (Q.biUnion fun p => Finset.univ.image p) fun q hq => by
      obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact hQ p hp j
    choose! Y hYProperty hY using hV (k + 1)
    obtain ⟨P, hPc, hP⟩ := ih (n + 1) (by omega) (Q.biUnion fun p => Finset.univ.biUnion fun T : Fin (k + 1) → Fin s =>
      (Z (k + 1)).biUnion fun q => (Y q).image fun q' => Fin.cons (rename T q') p) fun p' hp' => by
        obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨T, -, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q, hq, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
        exact Fin.cases ((IntPolyComplexity.complexity_rename_le T q').trans (hYProperty q (fun h => hZNoZero _ (h ▸ hq)) n (hZc _ q hq) q' hq'))
          fun j => (hQ p hp j).trans (hMonoX (Nat.le_succ n))
    refine ⟨P ∪ Q.image fun p => ⟨n, p⟩, fun p hp => (Finset.mem_union.1 hp).elim (hPc p) (im n (by omega) Q hQ p),
      fun F _ _ _ hd b hb p hp h0 hi => ?_⟩
    obtain ⟨r', u, ⟨h1, h2⟩, hm⟩ := H F hd b hb
    obtain ⟨r, T, hT, hr, hy⟩ := (hC Qbar s).1 n _ hi
    obtain rfl : r = k + 1 := by omega
    rcases h2 (k + 1) (by omega) T with ⟨q, hq, hqEvalZero⟩ | h3
    · obtain ⟨q', hq', h4, h5⟩ := hY q (fun h => hZNoZero _ (h ▸ hq)) _ hqEvalZero
      have hLast16 := hy (evalPartialDeriv2 b (rename T q')) (fun h => h5 (funext fun i => by
        have := congrFun h (T i)
        rwa [evalPartialDeriv2, pderiv_rename hT, aeval_rename] at this)) fun i hi => by
          rw [evalPartialDeriv2, pderiv_eq_zero_of_notMem_vars fun h => ?_, map_zero]
          obtain ⟨j, _, rfl⟩ := mem_vars_rename T q' h
          exact hi ⟨j, rfl⟩
      obtain ⟨p', hp', h7⟩ := hP F hd b hb (Fin.cons (rename T q') p) (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_biUnion.2
        ⟨T, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_image_of_mem _ hq'⟩⟩⟩)
        (Fin.cases (by rw [Fin.cons_zero, aeval_rename]; exact h4) fun j => h0 j)
        (by convert hLast16 using 2 with j; exact Fin.cases rfl (fun _ => rfl) j)
      exact ⟨p', Finset.mem_union_left _ hp', h7⟩
    · obtain ⟨σ, hσ⟩ := (hC Qbar s).2 _ _ u T h3
      exact ⟨⟨n, p⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), k + 1, fun a => u (σ a),
        ⟨hr, hσ, hi, fun j => ⟨h0 j, fun a => h1 _ _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) (h0 j)⟩⟩, comp hm σ⟩

end ControlledApproximation2

theorem controlled_approximation_holds : ControlledApproximation2 := by
  rintro ⟨domData, ⟨boundD, hCompD, -, hAuxD⟩, hD⟩ ⟨valData, ⟨boundV, hCompV, hCondV, hAuxV⟩, hV⟩ hC
  have hShiftD : ShiftChainCondition boundD := .of_computable hCompD
  have tV : ShiftChainCondition boundV := .of_computable hCompV
  obtain ⟨H, hHShift, -, hH⟩ := ShiftChainCondition.iterate (G := fun c => c + boundV (boundD c)) (by fun_prop)
  refine ⟨fun p => H (sz p), hHShift.comp ShiftChainCondition.id'.size, fun d s ε hε => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = sz (d, s, ofReal2 ε) := ⟨_, rfl⟩
  have hm' : m = d + (s + sz (ofReal2 ε)) := hm
  let x : ℕ → ℕ := fun n => Nat.rec 0 (fun _ t => t + m + boundV (boundD (t + m))) n
  have xs : ∀ n, x (n + 1) = x n + m + boundV (boundD (x n + m)) := fun _ => rfl
  obtain ⟨P, hPc, hP⟩ := ControlledApproximation2.exists_point_expansion_with_height_bound hC d s ε x (fun n => boundD (x n + m))
    (monotone_nat_of_le_succ fun n => by rw [xs]; omega)
    (fun n A hA => by
      obtain ⟨Z, h1, h2, h3⟩ := hD d s A ε hε (x n) hA
      refine ⟨Z, h1, fun k p hp => (h2 k p hp).trans ((hAuxD _).trans_eq (congrArg boundD ?_)), h3⟩
      show d + (s + (x n + sz (ofReal2 ε))) = _
      omega)
    (fun k q hq => by
      obtain ⟨Y, h1, h2⟩ := hV k q hq
      exact ⟨Y, fun n hn q' hq' => (h1 q' hq').trans ((hAuxV _).trans ((hCondV hn).trans (Nat.le_add_left _ _))), h2⟩)
    s 0 (zero_add s) {Fin.elim0} fun _ _ j => j.elim0
  refine ⟨P, fun p hp j => (hPc p hp j).trans ?_, fun F _ _ _ hd b hb =>
    hP F hd b hb _ (Finset.mem_singleton_self _) (fun j => j.elim0) linearIndependent_empty_type⟩
  beta_reduce
  rw [← hm]
  exact hH x s m (by omega) (Nat.zero_le _) fun i _ => ⟨x i + m, le_rfl, (xs i).le⟩

end ArithmeticCore.Vojta
