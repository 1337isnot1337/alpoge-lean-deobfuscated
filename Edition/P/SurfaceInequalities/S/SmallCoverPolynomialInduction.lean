/- Reading edition
Shows admissible coordinates restrict along index maps and inductively builds finite
families of integer polynomial systems covering all points, yielding small cover
polynomials from tangent coordinate, vanishing and selection facts.
-/

import P.SurfaceInequalities.T.TangentCoordinateStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4 MvPolynomial
open scoped Classical

private theorem AdmissibleCoords.comp {F : Type} [Field F] [Algebra F Qbar] {s r r' : ℕ} {b : Fin s → Qbar}
    {u : Fin r' → Fin s → Qbar} {η : ℝ} (h : AdmissibleCoords F b u η) (σ : Fin r → Fin r') : AdmissibleCoords F b (fun a => u (σ a)) η where
  hEquivariant γ i j e a := h.hEquivariant γ i j e (σ a)
  inf τ a := h.inf τ (σ a)
  fin v hWitness p hp hl := by
    obtain ⟨⟨ρ, c, h1, h2, h3⟩, h4, h5, hLast16⟩ := h.fin v hWitness p hp hl
    exact ⟨⟨fun a => ρ (σ a), c, fun a => h1 _, h2, fun a => h3 _⟩, fun a => h4 _, fun a => h5 _, fun a => hLast16 _⟩

private theorem exists_finite_family_of_point_expansions (hD : AdmissibleTangentCoords) (hV : LocalCharacterization) (hC : CoordinateConditions) (d s : ℕ) (ε : ℝ) (hε : 0 < ε) (k : ℕ) : ∀ n, n + k = s →
    ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
      ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → Qbar, PointBounds2 F b → ∀ p ∈ Q, (∀ j, aeval b (p j) = 0) →
        LinearIndependent Qbar (fun j => evalPartialDeriv2 b (p j)) →
        ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → Qbar), IsRegularLocalData p.2 b u ∧ AdmissibleCoords F b u (ε * (ht b + 1)) := by
  induction k with
  | zero =>
    intro n hn Q
    refine ⟨Q.image fun p => ⟨n, p⟩, fun F _ _ _ _ b _ p hp h0 hi => ⟨⟨n, p⟩, Finset.mem_image_of_mem _ hp, 0, Fin.elim0,
      ⟨hn, linearIndependent_empty_type, hi, fun j => ⟨h0 j, fun a => a.elim0⟩⟩, fun _ _ _ _ a => a.elim0,
      fun _ a => a.elim0, fun v _ _ _ _ => ⟨⟨Fin.elim0, 0, fun a => a.elim0, fun _ => by simp, fun a => a.elim0⟩,
        fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩⟩⟩
  | succ k ih =>
    intro n hn Q
    obtain ⟨Z, hZSpec, H⟩ := hD d s (Q.biUnion fun p => Finset.univ.image p) ε hε
    choose! Y hY using hV (k + 1)
    obtain ⟨P, hP⟩ := ih (n + 1) (by omega) (Q.biUnion fun p => Finset.univ.biUnion fun T : Fin (k + 1) → Fin s =>
      (Z (k + 1)).biUnion fun q => (Y q).image fun q' => Fin.cons (rename T q') p)
    refine ⟨P ∪ Q.image fun p => ⟨n, p⟩, fun F _ _ _ hd b hb p hp h0 hi => ?_⟩
    obtain ⟨r', u, ⟨h1, h2⟩, hm⟩ := H F hd b hb
    obtain ⟨r, T, hT, hr, hy⟩ := (hC Qbar s).1 n _ hi
    obtain rfl : r = k + 1 := by omega
    rcases h2 (k + 1) (by omega) T with ⟨q, hq, hqEval3⟩ | h3
    · obtain ⟨q', hq', h4, h5⟩ := hY q (fun h => hZSpec _ (h ▸ hq)) _ hqEval3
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
          ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) (h0 j)⟩⟩, hm.comp σ⟩

theorem small_cover_polynomials_hold : SmallCoverReduction := fun hD hV hC d s ε hε => by
  obtain ⟨P, hP⟩ := exists_finite_family_of_point_expansions hD hV hC d s ε hε s 0 (zero_add s) {Fin.elim0}
  exact ⟨P, fun F _ _ _ hd b hb => hP F hd b hb _ (Finset.mem_singleton_self _) (fun j => j.elim0)
    linearIndependent_empty_type⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
