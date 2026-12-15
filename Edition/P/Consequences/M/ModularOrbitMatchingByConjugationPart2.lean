/- Reading edition
Transfers orbit polynomial identities through cyclotomic coefficient conjugation to obtain
one modular group element matching all function values at points with conjugate
j-invariants.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.G.GaloisCompatibilityOfJPolynomialSeriesPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section WeierstrassTheory

variable {p : ℕ}

private theorem has_shifted_q_expansion_neg {A : ℕ} {F : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : HasShiftedQExpansion p A F φ) : HasShiftedQExpansion p A (-F) (-φ) := by
  refine ⟨h.1.neg, fun τ => ?_⟩
  simpa [neg_mul, mul_neg] using (h.2 τ).neg

private theorem has_shifted_q_expansion_const_of_support (r : ℂ) (φ : ℕ → ℂ) (h0 : φ 0 = r)
    (h : ∀ n, n ≠ 0 → φ n = 0) : HasShiftedQExpansion p 0 (fun _ => r) φ := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  have := hasSum_single (f := fun n => φ n * Function.Periodic.qParam p τ ^ n) 0
    (fun b hb => by simp [h b hb])
  simpa [h0] using this

private theorem eq_of_same_shifted_q_expansion {A : ℕ} {F F' : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : HasShiftedQExpansion p A F φ) (h' : HasShiftedQExpansion p A F' φ) : F = F' := by
  funext τ
  exact mul_left_cancel₀ (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
    ((h.2 τ).unique (h'.2 τ))

variable [Fact p.Prime]

private theorem shift_cyclotomic_q_expansion {A : ℕ} {F : ℍ → ℂ} {c : ℕ → cyclotomicIntegers p}
    (h : HasShiftedQExpansion p A F fun k => (c k : ℂ)) (B : ℕ) :
    HasShiftedQExpansion p (A + B) F
      fun k => ((if B ≤ k then c (k - B) else 0 : cyclotomicIntegers p) : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have e : (fun k => ((if B ≤ k then c (k - B) else 0 : cyclotomicIntegers p) : ℂ)) =
      fun n => if B ≤ n then (c (n - B) : ℂ) else 0 := by
    funext k
    split_ifs <;> simp
  rw [e]
  exact h.shift B

variable (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p)

private theorem shift_mapped_cyclotomic_q_expansion {A : ℕ} {F : ℍ → ℂ} {c : ℕ → cyclotomicIntegers p}
    (h : HasShiftedQExpansion p A F fun k => (σ (c k) : ℂ)) (B : ℕ) :
    HasShiftedQExpansion p (A + B) F fun k => (σ (if B ≤ k then c (k - B) else 0) : ℂ) := by
  have e : (fun k => (σ (if B ≤ k then c (k - B) else 0) : ℂ)) =
      fun k => ((if B ≤ k then σ (c (k - B)) else 0 : cyclotomicIntegers p) : ℂ) := by
    funext k
    split_ifs <;> simp
  rw [e]
  exact shift_cyclotomic_q_expansion (c := fun k => σ (c k)) h B

private def conjugateQExpansionPairs : Set ((ℍ → ℂ) × (ℍ → ℂ)) :=
  {x | ∃ (A : ℕ) (c : ℕ → cyclotomicIntegers p), HasShiftedQExpansion p A x.1 (fun k => (c k : ℂ)) ∧
    HasShiftedQExpansion p A x.2 fun k => (σ (c k) : ℂ)}

private theorem exists_shifted_conjugate_coeffs {A : ℕ} {x : (ℍ → ℂ) × (ℍ → ℂ)} {c : ℕ → cyclotomicIntegers p}
    (h₁ : HasShiftedQExpansion p A x.1 fun k => (c k : ℂ))
    (h₂ : HasShiftedQExpansion p A x.2 fun k => (σ (c k) : ℂ)) (B : ℕ) :
    ∃ c' : ℕ → cyclotomicIntegers p, HasShiftedQExpansion p (A + B) x.1 (fun k => (c' k : ℂ)) ∧
      HasShiftedQExpansion p (A + B) x.2 fun k => (σ (c' k) : ℂ) :=
  ⟨_, shift_cyclotomic_q_expansion h₁ B, shift_mapped_cyclotomic_q_expansion σ h₂ B⟩

private theorem const_mem_galois_expansion_pairs (r : cyclotomicIntegers p) :
    ((fun _ => (r : ℂ)), (fun _ => (σ r : ℂ))) ∈ conjugateQExpansionPairs σ := by
  refine ⟨0, fun n => if n = 0 then r else 0, ?_, ?_⟩
  · exact has_shifted_q_expansion_const_of_support _ _ (by simp) (fun n hn => by simp [hn])
  · exact has_shifted_q_expansion_const_of_support _ _ (by simp) (fun n hn => by simp [hn])

private def galoisExpansionSubring : Subring ((ℍ → ℂ) × (ℍ → ℂ)) where
  carrier := conjugateQExpansionPairs σ
  mul_mem' := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rintro x y ⟨A, c, hx₁, hx₂⟩ ⟨B, d, hy₁, hy₂⟩
    refine ⟨A + B, fun n => ∑ i ∈ Finset.range (n + 1), c i * d (n - i), ?_, ?_⟩
    · convert hx₁.mul hy₁ using 1
      funext n
      simp
    · convert hx₂.mul hy₂ using 1
      funext n
      simp
  one_mem' := by
    have := const_mem_galois_expansion_pairs σ 1
    simp only [map_one, OneMemClass.coe_one] at this
    exact this
  add_mem' := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rintro x y ⟨A, c, hx₁, hx₂⟩ ⟨B, d, hy₁, hy₂⟩
    obtain ⟨c', hc₁, hc₂⟩ := exists_shifted_conjugate_coeffs σ hx₁ hx₂ B
    obtain ⟨d', hd₁, hd₂⟩ := exists_shifted_conjugate_coeffs σ hy₁ hy₂ A
    rw [Nat.add_comm B A] at hd₁ hd₂
    refine ⟨A + B, c' + d', ?_, ?_⟩
    · convert hc₁.add hd₁ using 1
    · convert hc₂.add hd₂ using 1
      funext n
      simp
  zero_mem' := by
    have := const_mem_galois_expansion_pairs σ 0
    simp only [map_zero, ZeroMemClass.coe_zero] at this
    exact this
  neg_mem' := by
    rintro x ⟨A, c, hx₁, hx₂⟩
    refine ⟨A, -c, ?_, ?_⟩
    · convert has_shifted_q_expansion_neg hx₁ using 1
    · convert has_shifted_q_expansion_neg hx₂ using 1
      funext n
      simp

private theorem snd_eq_of_fst_eq_of_mem_galois_pairs {x y : (ℍ → ℂ) × (ℍ → ℂ)} (hx : x ∈ conjugateQExpansionPairs σ)
    (hy : y ∈ conjugateQExpansionPairs σ) (h : x.1 = y.1) : x.2 = y.2 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨A, c, hx₁, hx₂⟩ := hx
  obtain ⟨B, d, hy₁, hy₂⟩ := hy
  obtain ⟨c', hc₁, hc₂⟩ := exists_shifted_conjugate_coeffs σ hx₁ hx₂ B
  obtain ⟨d', hd₁, hd₂⟩ := exists_shifted_conjugate_coeffs σ hy₁ hy₂ A
  rw [Nat.add_comm B A] at hd₁ hd₂
  rw [h] at hc₁
  have e := hc₁.unique2 hd₁
  have e' : c' = d' := funext fun k => Subtype.ext (by simpa using congrFun e k)
  subst e'
  exact eq_of_same_shifted_q_expansion hc₂ hd₂

end WeierstrassTheory

private theorem orbit_polynomial_map_of_coeff_equiv (hJEstimate5 : jIntegralExpansion) {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → cyclotomicIntegers p) (M : ℕ)
    (hf : ∀ a, HasShiftedQExpansion p M (f a) fun k => (β a k : ℂ))
    (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (S : Finset (Equiv.Perm ι)) (H : MvPolynomial (Option ι) (Polynomial (cyclotomicIntegers p)))
    (hH : ∀ τ : ℍ, ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomicIntegers p).subtype (modularJ τ)) H)
    (τ : ℍ) :
    ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (l (e a)) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomicIntegers p).subtype (modularJ τ))
        (MvPolynomial.map
          (Polynomial.mapRingHom (σ : cyclotomicIntegers p →+* cyclotomicIntegers p)) H) := by
  let G := galoisExpansionSubring σ
  let F : ι → G := fun b => ⟨(f b, f (l b)), M, β b, hf b, by simpa only [hl] using hf (l b)⟩
  let Q : MvPolynomial (Option ι) G :=
    ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (F (e a)))
  let ψ₁ : ℍ → G →+* ℂ := fun t => ((Pi.evalRingHom (fun _ : ℍ => ℂ) t).comp
    (RingHom.fst (ℍ → ℂ) (ℍ → ℂ))).comp G.subtype
  let ψ₂ : ℍ → G →+* ℂ := fun t => ((Pi.evalRingHom (fun _ : ℍ => ℂ) t).comp
    (RingHom.snd (ℍ → ℂ) (ℍ → ℂ))).comp G.subtype
  have h₁ : ∀ t, MvPolynomial.map (ψ₁ t) Q = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (e a) t)) := by
    intro t
    simp [Q, map_prod, MvPolynomial.map_X, MvPolynomial.map_C, ψ₁, F]
  have h₂ : MvPolynomial.map (ψ₂ τ) Q = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ)) := by
    simp [Q, map_prod, MvPolynomial.map_X, MvPolynomial.map_C, ψ₂, F]
  rw [← h₂]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  have hx : (Q.coeff m : (ℍ → ℂ) × (ℍ → ℂ)).1 =
      fun t => Polynomial.aeval (modularJ t) (H.coeff m) := by
    funext t
    have := congrArg (fun P : MvPolynomial (Option ι) ℂ => P.coeff m) ((h₁ t).trans (hH t))
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at this
    exact this
  obtain ⟨A, c, hc₁, hc₂⟩ := (Q.coeff m).2
  rw [hx] at hc₁
  have hy : ((fun t => Polynomial.aeval (modularJ t) (H.coeff m)),
      fun t => Polynomial.aeval (modularJ t) ((H.coeff m).map
        (σ : cyclotomicIntegers p →+* cyclotomicIntegers p))) ∈ conjugateQExpansionPairs σ :=
    ⟨A, c, hc₁, j_polynomial_expansion_map_aut hJEstimate5 _ A c hc₁ σ⟩
  have := snd_eq_of_fst_eq_of_mem_galois_pairs σ (Q.coeff m).2 hy hx
  exact congrFun this τ

private theorem exists_perm_matching_conjugate_values (hJEstimate5 : jIntegralExpansion) {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → cyclotomicIntegers p) (M : ℕ)
    (hf : ∀ a, HasShiftedQExpansion p M (f a) fun k => (β a k : ℂ))
    (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (E : Subfield ℂ) (hE : ∀ x ∈ cyclotomicIntegers p, x ∈ E) (s : E →+* ℂ)
    (hs : ∀ x (hx : x ∈ cyclotomicIntegers p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ τ' : ℍ) (hWitness : ∀ a, f a τ₀ ∈ E) (hj : modularJ τ₀ ∈ E)
    (hj' : modularJ τ' = s ⟨modularJ τ₀, hj⟩)
    (S : Finset (Equiv.Perm ι)) (hS : 1 ∈ S)
    (H : MvPolynomial (Option ι) (Polynomial (cyclotomicIntegers p)))
    (hH : ∀ τ : ℍ, ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
        MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomicIntegers p).subtype (modularJ τ)) H) :
    ∃ e ∈ S, ∀ a, s ⟨f (e a) τ₀, hWitness _⟩ = f (l a) τ' := by
  classical
  have hrel := orbit_polynomial_map_of_coeff_equiv hJEstimate5 f β M hf σ l hl S H hH τ'
  let incl : cyclotomicIntegers p →+* E :=
    (cyclotomicIntegers p).subtype.codRestrict E fun x => hE x x.2
  let ε : Polynomial (cyclotomicIntegers p) →+* E := Polynomial.eval₂RingHom incl ⟨modularJ τ₀, hj⟩
  have hε : E.subtype.comp ε = Polynomial.eval₂RingHom (cyclotomicIntegers p).subtype (modularJ τ₀) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [ε, incl]
      rfl
    · simp [ε]
  have hEpsProductBound : s.comp ε = (Polynomial.eval₂RingHom (cyclotomicIntegers p).subtype (modularJ τ')).comp
      (Polynomial.mapRingHom (σ : cyclotomicIntegers p →+* cyclotomicIntegers p)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.coe_mapRingHom, Polynomial.map_C, RingHom.coe_coe, Polynomial.eval₂_C,
        Subring.subtype_apply]
      change s (Polynomial.eval₂ incl _ (Polynomial.C r)) = _
      rw [Polynomial.eval₂_C]
      exact hs r r.2
    · simpa [ε] using hj'.symm
  let hMeasureEq : MvPolynomial (Option ι) E := ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
    MvPolynomial.X (some a) * MvPolynomial.C (⟨f (e a) τ₀, hWitness _⟩ : E))
  have hDetermined2 : hMeasureEq = MvPolynomial.map ε H := by
    apply MvPolynomial.map_injective E.subtype Subtype.val_injective
    rw [MvPolynomial.map_map, hε, ← hH τ₀]
    simp [hMeasureEq, map_prod, MvPolynomial.map_X, MvPolynomial.map_C]
  have hMainBound : ∏ e ∈ S, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) *
      MvPolynomial.C (s ⟨f (e a) τ₀, hWitness _⟩)) = ∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ')) := by
    rw [hrel, MvPolynomial.map_map, ← hEpsProductBound, ← MvPolynomial.map_map, ← hDetermined2]
    simp [hMeasureEq, map_prod, MvPolynomial.map_X, MvPolynomial.map_C]
  let w : Option ι → MvPolynomial ι ℂ := fun o =>
    o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (f (l a) τ')) MvPolynomial.X
  have hz := congrArg (MvPolynomial.aeval w) hMainBound
  have hR : MvPolynomial.aeval w (∏ e ∈ S, (MvPolynomial.X none - ∑ a,
      MvPolynomial.X (some a) * MvPolynomial.C (f (l (e a)) τ'))) = 0 := by
    rw [map_prod]
    refine Finset.prod_eq_zero hS ?_
    simp [w]
  rw [hR, map_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨e, he, hzE⟩ := hz
  refine ⟨e, he, fun a => ?_⟩
  have : f (l a) τ' - s ⟨f (e a) τ₀, hWitness _⟩ = 0 := by
    simpa [w] using congrArg (MvPolynomial.eval fun b => if b = a then (1 : ℂ) else 0) hzE
  exact (sub_eq_zero.1 this).symm

theorem exists_smul_matching_conjugate_values (hTranslate2 : orbitPolynomialIntegral) (hJEstimate5 : jIntegralExpansion) {p : ℕ} [Fact p.Prime]
    {ι : Type} [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (β : ι → ℕ → cyclotomicIntegers p)
    (M : ℕ) (hf : ∀ a, HasShiftedQExpansion p M (f a) fun k => (β a k : ℂ))
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ)
    (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) (l : ι ≃ ι) (hl : ∀ a k, σ (β a k) = β (l a) k)
    (E : Subfield ℂ) (hE : ∀ x ∈ cyclotomicIntegers p, x ∈ E) (s : E →+* ℂ)
    (hs : ∀ x (hx : x ∈ cyclotomicIntegers p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ τ' : ℍ) (hWitness : ∀ a, f a τ₀ ∈ E) (hj : modularJ τ₀ ∈ E)
    (hj' : modularJ τ' = s ⟨modularJ τ₀, hj⟩) :
    ∃ g : SL(2, ℤ), ∀ a, s ⟨f (g • a) τ₀, hWitness _⟩ = f (l a) τ' := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨H, hH⟩ := hTranslate2 (cyclotomicIntegers p) ι p M f (Fact.out : p.Prime).pos
    (fun a => ⟨fun k => (β a k : ℂ), fun k => (β a k).2, hf a⟩) hinv
  obtain ⟨e, he, heProp⟩ := exists_perm_matching_conjugate_values hJEstimate5 f β M hf σ l hl E hE s hs τ₀ τ' hWitness hj hj' _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => by simp⟩) H hH
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 he).2
  refine ⟨g, fun a => ?_⟩
  rw [← heProp a, hg a]

end ArithmeticResults
