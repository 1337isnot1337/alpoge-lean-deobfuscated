/- Reading edition
Uses bounded integer polynomial substitution to represent a composition of group law
coordinates and an auxiliary polynomial map uniformly over base algebras.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
open MvPolynomial ArithmeticCore.V.Vojta

variable (S : ProductCompatibility)

private theorem bounded_aeval {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded2 b (f i)) : Bounded2 (a + a * b) (aeval f P) :=
  (polynomial_bound_properties2 σ τ a b P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem bounded_mono21 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (hP : Bounded2 a P) :
    Bounded2 b P :=
  (polynomial_bound_properties2 σ σ a b P P).1 hab hP

private theorem bounded_X {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded2 b (X i : MvPolynomial σ ℤ) :=
  bounded_mono21 hb ((polynomial_bound_properties2 σ σ b b (X i) (X i)).2.2.1 i)

private theorem aeval_aeval4 {σ τ B : Type} [CommRing B] (F : σ → MvPolynomial τ ℤ) (y : τ → B)
    (P : MvPolynomial σ ℤ) : aeval y (aeval F P) = aeval (fun i => aeval y (F i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aeval_law_eq_specialised {R : Type} [CommRing R] [Algebra S.k R] {θ : S.k} {j : Fin S.G.n} {l : Fin (S.r + 1)}
    {q : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ}
    (hq : aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = S.G.law j l)
    (u v : Fin (S.r + 1) → R) :
    aeval (Sum.elim u v) (S.G.law j l) = aeval (fun o => Option.elim o (algebraMap S.k R θ) (Sum.elim u v)) q := by
  rw [← hq]
  have h := congrArg (fun φ : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ →ₐ[ℤ] R => φ q)
    (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X)
      ((aeval (Sum.elim u v) : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k →ₐ[S.k] R).restrictScalars ℤ))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h
  rw [h]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  rcases o with _ | o <;> simp

theorem exists_bounded_group_law_composition {g M : ℕ} {θ : S.k} (hS : S.DataAndLawsOfSize g θ) (hgLeM3 : g ≤ M) (hM : 1 ≤ M) {κ : Type}
    (c : κ → S.E) (A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hA : ∀ l, Bounded2 M (A l))
    (j₀ j₁ j₂ : Fin S.G.n) (coords9 e basePoint33 v : Fin (S.r + 1) → S.E)
    (hBaseDef : ∀ i, basePoint33 i = aeval (Sum.elim e coords9) (S.G.law j₀ i))
    (hWitness : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e basePoint33) (S.G.law j₁ l')) c) (A m))
    (W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E)
    (hW : ∀ p, W p = Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim coords9 e))) :
    ∃ U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ,
      (∀ l, Bounded2 (5 * M ^ 4) (U l)) ∧
      (∀ l, ∃ bounded11 : MvPolynomial (Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ, Bounded2 (5 * M ^ 4) bounded11 ∧
        aeval W bounded11 = aeval (Sum.elim e W) (U l)) ∧
      ∀ (R : Type) [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
        (x : Fin (S.r + 1) → R) l,
        aeval (Sum.elim x fun p => algebraMap S.E R (W p)) (U l) =
          aeval (Sum.elim (fun m => aeval (Sum.elim (fun l' =>
            aeval (Sum.elim x fun i => algebraMap S.E R (basePoint33 i)) (S.G.law j₁ l')) fun i => algebraMap S.E R (c i))
              (A m)) fun m => algebraMap S.E R (v m)) (S.G.law j₂ l) := by
  classical
  obtain ⟨_, -, hL⟩ := hS
  choose q hq hEvalRel2 using hL
  let substMap : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ := fun p => X (Sum.inr p)
  let coordPolyMap : Fin S.G.n → Fin (S.r + 1) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun j l u w => aeval (fun o => Option.elim o (substMap none) (Sum.elim u w)) (q j l)
  let basisPolys : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => substMap (some (Sum.inr (Sum.inr l)))
  let xU : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => substMap (some (Sum.inr (Sum.inl l)))
  let basisPolys2 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => coordPolyMap j₀ l basisPolys xU
  let polyMap : (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun u m => aeval (Sum.elim u fun i => substMap (some (Sum.inl i))) (A m)
  let composedPoly := polyMap fun l => coordPolyMap j₁ l basisPolys basisPolys2
  let U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => coordPolyMap j₂ l (polyMap fun l' => coordPolyMap j₁ l' (fun i => X (Sum.inl i)) basisPolys2) composedPoly
  have hq' : ∀ j l, Bounded2 M (q j l) := fun j l => bounded_mono21 hgLeM3 (hq j l)
  have hBoundedComp : ∀ {b : ℕ}, 1 ≤ b → ∀ j l u w, (∀ i, Bounded2 b (u i)) → (∀ i, Bounded2 b (w i)) →
      Bounded2 (M + M * b) (coordPolyMap j l u w) := by
    intro b hb j l u w hu hw
    refine bounded_aeval (hq' j l) _ fun o => ?_
    rcases o with _ | (i | i)
    · exact bounded_X hb _
    · exact hu i
    · exact hw i
  have haU : ∀ {b : ℕ}, 1 ≤ b → ∀ u, (∀ i, Bounded2 b (u i)) → ∀ m, Bounded2 (M + M * b) (polyMap u m) := by
    intro b hb u hu m
    refine bounded_aeval (hA m) _ fun o => ?_
    rcases o with i | i
    · exact hu i
    · exact bounded_X hb _
  have hCoordPolysBounded : ∀ i, Bounded2 (M + M * 1) (basisPolys2 i) := fun i =>
    hBoundedComp le_rfl j₀ i basisPolys xU (fun _ => bounded_X le_rfl _) fun _ => bounded_X le_rfl _
  have hb1 : 1 ≤ M + M * 1 := by omega
  have h1 : ∀ i, Bounded2 (M + M * (M + M * 1)) (coordPolyMap j₁ i basisPolys basisPolys2) := fun i =>
    hBoundedComp hb1 j₁ i basisPolys basisPolys2 (fun _ => bounded_X hb1 _) hCoordPolysBounded
  have hEachBounded : ∀ i, Bounded2 (M + M * (M + M * 1)) (coordPolyMap j₁ i (fun i => X (Sum.inl i)) basisPolys2) := fun i =>
    hBoundedComp hb1 j₁ i _ basisPolys2 (fun _ => bounded_X hb1 _) hCoordPolysBounded
  have hb2 : 1 ≤ M + M * (M + M * 1) := by omega
  have h2 : ∀ m, Bounded2 (M + M * (M + M * (M + M * 1))) (composedPoly m) := haU hb2 _ h1
  have h2' : ∀ m, Bounded2 (M + M * (M + M * (M + M * 1))) (polyMap (fun l' => coordPolyMap j₁ l' (fun i => X (Sum.inl i)) basisPolys2) m) :=
    haU hb2 _ hEachBounded
  have hOneLe : 1 ≤ M + M * (M + M * (M + M * 1)) := by omega
  have h3 : ∀ l, Bounded2 (M + M * (M + M * (M + M * (M + M * 1)))) (U l) := fun l => hBoundedComp hOneLe j₂ l _ _ h2' h2
  have hle : M + M * (M + M * (M + M * (M + M * 1))) ≤ 5 * M ^ 4 := by
    have h2 : M ≤ M ^ 2 := by nlinarith
    have h3 : M ^ 2 ≤ M ^ 3 := by nlinarith
    have h4 : M ^ 3 ≤ M ^ 4 := by nlinarith
    nlinarith
  refine ⟨U, fun l => bounded_mono21 hle (h3 l), fun l => ?_, fun R _ _ _ _ x l => ?_⟩
  · refine ⟨rename (Sum.elim (fun i => some (Sum.inr (Sum.inr i))) id) (U l),
      (polynomial_bound_properties2 _ _ _ 0 (U l) (U l)).2.2.2.2.2.2.2.2.2.1 (bounded_mono21 hle (h3 l)) _, ?_⟩
    rw [aeval_rename]
    refine congrArg (fun f => aeval f (U l)) (funext fun s => ?_)
    rcases s with i | p
    · simp [hW]
    · rfl
  · set evalHom := (aeval (Sum.elim x fun p => algebraMap S.E R (W p)) :
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ →ₐ[ℤ] R)
    have hθ : evalHom (substMap none) = algebraMap S.k R θ := by
      simp [evalHom, substMap, hW, IsScalarTower.algebraMap_apply S.k S.E R]
    have hF : ∀ j l u w,
        evalHom (coordPolyMap j l u w) = aeval (Sum.elim (fun i => evalHom (u i)) fun i => evalHom (w i)) (S.G.law j l) := by
      intro j l u w
      rw [aeval_law_eq_specialised S (hEvalRel2 j l)]
      change evalHom (aeval _ (q j l)) = _
      rw [aeval_aeval4]
      refine congrArg (fun f => aeval f (q j l)) (funext fun o => ?_)
      rcases o with _ | (i | i)
      · exact hθ
      · rfl
      · rfl
    have haF : ∀ u m, evalHom (polyMap u m) = aeval (Sum.elim (fun i => evalHom (u i)) fun i => algebraMap S.E R (c i)) (A m) := by
      intro u m
      change evalHom (aeval _ (A m)) = _
      rw [aeval_aeval4]
      refine congrArg (fun f => aeval f (A m)) (funext fun o => ?_)
      rcases o with i | i
      · rfl
      · simp [evalHom, substMap, hW]
    have hE : ∀ j l (u w : Fin (S.r + 1) → S.E), aeval (Sum.elim (fun i => algebraMap S.E R (u i))
        fun i => algebraMap S.E R (w i)) (S.G.law j l) = algebraMap S.E R (aeval (Sum.elim u w) (S.G.law j l)) := by
      intro j l u w
      rw [← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (S.G.law j l)) (funext fun s => ?_)
      rcases s with i | i <;> rfl
    have hEvalCoordPolys : ∀ i, evalHom (basisPolys2 i) = algebraMap S.E R (basePoint33 i) := by
      intro i
      rw [hF, hBaseDef i, ← hE]
      refine congrArg (fun f => aeval f (S.G.law j₀ i)) (funext fun s => ?_)
      rcases s with i | i <;> simp [evalHom, basisPolys, xU, substMap, hW]
    have hv' : ∀ m, evalHom (composedPoly m) = algebraMap S.E R (v m) := by
      intro m
      rw [haF, hWitness m, ← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl, Function.comp_apply]
        rw [hF, ← hE]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [evalHom, basisPolys, substMap, hW]
        · exact hEvalCoordPolys i
      · rfl
    change evalHom (coordPolyMap j₂ l _ composedPoly) = _
    rw [hF]
    refine congrArg (fun f => aeval f (S.G.law j₂ l)) (funext fun s => ?_)
    rcases s with m | m
    · simp only [Sum.elim_inl]
      rw [haF]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl]
        rw [hF]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [evalHom]
        · exact hEvalCoordPolys i
      · rfl
    · exact hv' m

end ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
