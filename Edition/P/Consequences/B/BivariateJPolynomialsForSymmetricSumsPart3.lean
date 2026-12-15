/- Reading edition
Combines closure of cyclotomic double q-expansions with determinant-preserving reindexing
to express elementary symmetric functions as polynomials in two j-values of degree at most
⌊kA/p⌋ in each variable.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart3
public import P.Consequences.G.GoodApproxDoubleQExpansionPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

@[instance_reducible] private def natPairHasAntidiagonal : Finset.HasAntidiagonal (ℕ × ℕ) where
  antidiagonal n := ((Finset.range (n.1 + 1) ×ˢ Finset.range (n.2 + 1)) ×ˢ
    (Finset.range (n.1 + 1) ×ˢ Finset.range (n.2 + 1))).filter fun x => x.1 + x.2 = n
  mem_antidiagonal := by
    intro n a
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.ext_iff,
      Prod.fst_add, Prod.snd_add]
    omega

attribute [local instance] natPairHasAntidiagonal

private def HasIntegralDoubleQExpansion (p : ℕ) [Fact p.Prime] (a : ℕ) (f : ℍ → ℍ → ℂ) : Prop :=
  ∃ c : ℕ × ℕ → cyclotomicIntegers p, ∀ τ₁ τ₂ : ℍ,
    Summable (fun q : ℕ × ℕ => ‖(c q : ℂ) * Function.Periodic.qParam p τ₁ ^ q.1 *
      Function.Periodic.qParam p τ₂ ^ q.2‖) ∧
    HasSum (fun q : ℕ × ℕ => (c q : ℂ) * Function.Periodic.qParam p τ₁ ^ q.1 *
        Function.Periodic.qParam p τ₂ ^ q.2)
      (Function.Periodic.qParam p τ₁ ^ a * Function.Periodic.qParam p τ₂ ^ a * f τ₁ τ₂)

private lemma integral_double_q_expansion_zero (a : ℕ) : HasIntegralDoubleQExpansion p a fun _ _ => 0 :=
  ⟨0, fun _ _ => by simp [summable_zero, hasSum_zero]⟩

private lemma integral_double_q_expansion_one : HasIntegralDoubleQExpansion p 0 fun _ _ => 1 := by
  refine ⟨fun q => if q = 0 then 1 else 0, fun τ₁ τ₂ => ?_⟩
  have h : (fun q : ℕ × ℕ => (((if q = 0 then 1 else 0 : cyclotomicIntegers p)) : ℂ) *
      Function.Periodic.qParam p τ₁ ^ q.1 * Function.Periodic.qParam p τ₂ ^ q.2) =
      fun q => if q = 0 then (1 : ℂ) else 0 := by
    funext q
    split_ifs with hq <;> simp [hq]
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun q hq => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hq
    simp [hq]
  · rw [h]
    simpa using hasSum_ite_eq (0 : ℕ × ℕ) (1 : ℂ)

private lemma HasIntegralDoubleQExpansion.add {a : ℕ} {f g : ℍ → ℍ → ℂ} (hf : HasIntegralDoubleQExpansion p a f)
    (hg : HasIntegralDoubleQExpansion p a g) : HasIntegralDoubleQExpansion p a fun τ₁ τ₂ => f τ₁ τ₂ + g τ₁ τ₂ := by
  obtain ⟨c₁, h₁⟩ := hf
  obtain ⟨c₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, fun τ₁ τ₂ => ?_⟩
  obtain ⟨hs₁, hh₁⟩ := h₁ τ₁ τ₂
  obtain ⟨hs₂, hh₂⟩ := h₂ τ₁ τ₂
  simp only [Pi.add_apply, Subring.coe_add, add_mul, mul_add]
  exact ⟨(hs₁.add hs₂).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => norm_add_le _ _,
    hh₁.add hh₂⟩

private lemma HasIntegralDoubleQExpansion.mul {a b : ℕ} {f g : ℍ → ℍ → ℂ} (hf : HasIntegralDoubleQExpansion p a f)
    (hg : HasIntegralDoubleQExpansion p b g) : HasIntegralDoubleQExpansion p (a + b) fun τ₁ τ₂ => f τ₁ τ₂ * g τ₁ τ₂ := by
  obtain ⟨c₁, h₁⟩ := hf
  obtain ⟨c₂, h₂⟩ := hg
  refine ⟨fun q => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal q, c₁ kl.1 * c₂ kl.2, fun τ₁ τ₂ => ?_⟩
  obtain ⟨hs₁, hh₁⟩ := h₁ τ₁ τ₂
  obtain ⟨hs₂, hh₂⟩ := h₂ τ₁ τ₂
  set x := Function.Periodic.qParam p τ₁
  set y := Function.Periodic.qParam p τ₂
  set F₁ : ℕ × ℕ → ℂ := fun q => (c₁ q : ℂ) * x ^ q.1 * y ^ q.2
  set F₂ : ℕ × ℕ → ℂ := fun q => (c₂ q : ℂ) * x ^ q.1 * y ^ q.2
  have key : (fun q : ℕ × ℕ => ((∑ kl ∈ Finset.HasAntidiagonal.antidiagonal q, c₁ kl.1 * c₂ kl.2 :
      cyclotomicIntegers p) : ℂ) * x ^ q.1 * y ^ q.2) =
      fun q => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal q, F₁ kl.1 * F₂ kl.2 := by
    funext q
    rw [show ((∑ kl ∈ Finset.HasAntidiagonal.antidiagonal q, c₁ kl.1 * c₂ kl.2 :
        cyclotomicIntegers p) : ℂ) =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal q, (c₁ kl.1 : ℂ) * c₂ kl.2 from
      map_sum (cyclotomicIntegers p).subtype _ _, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hCeil => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hCeil
    subst hCeil
    simp only [F₁, F₂, Prod.fst_add, Prod.snd_add, pow_add]
    ring
  rw [key]
  have hFirstSum2 : Summable fun q => ‖F₁ q‖ := hs₁
  have hSecondAux11 : Summable fun q => ‖F₂ q‖ := hs₂
  have hProdBound : Summable fun z : (ℕ × ℕ) × (ℕ × ℕ) => F₁ z.1 * F₂ z.2 :=
    summable_mul_of_summable_norm hFirstSum2 hSecondAux11
  have hconv := summable_sum_mul_antidiagonal_of_summable_mul hProdBound
  have hProdAux10 : Summable fun z : (ℕ × ℕ) × (ℕ × ℕ) => ‖F₁ z.1‖ * ‖F₂ z.2‖ :=
    Summable.mul_of_nonneg hFirstSum2 hSecondAux11 (fun _ => norm_nonneg _) fun _ => norm_nonneg _
  have hnorm : Summable fun q : ℕ × ℕ =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal q, ‖F₁ kl.1‖ * ‖F₂ kl.2‖ :=
    summable_sum_mul_antidiagonal_of_summable_mul (f := fun q => ‖F₁ q‖) (g := fun q => ‖F₂ q‖)
      hProdAux10
  refine ⟨hnorm.of_nonneg_of_le (fun _ => norm_nonneg _) fun q => ?_, ?_⟩
  · have hq := congrFun key q
    beta_reduce at hq ⊢
    rw [hq]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl _ => norm_mul_le _ _)
  convert hconv.hasSum using 1
  rw [← hs₁.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hs₂.of_norm hProdBound, hh₁.tsum_eq,
    hh₂.tsum_eq]
  ring

private lemma HasIntegralDoubleQExpansion.finset_sum8 {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℍ → ℂ) (a : ℕ)
    (h : ∀ i ∈ s, HasIntegralDoubleQExpansion p a (F i)) :
    HasIntegralDoubleQExpansion p a fun τ₁ τ₂ => ∑ i ∈ s, F i τ₁ τ₂ := by
  induction s using Finset.cons_induction with
  | empty => simpa using integral_double_q_expansion_zero a
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i s)).add
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

private lemma HasIntegralDoubleQExpansion.finset_prod7 {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℍ → ℂ) (a : ℕ)
    (h : ∀ i ∈ s, HasIntegralDoubleQExpansion p a (F i)) :
    HasIntegralDoubleQExpansion p (s.card * a) fun τ₁ τ₂ => ∏ i ∈ s, F i τ₁ τ₂ := by
  induction s using Finset.cons_induction with
  | empty => simpa using integral_double_q_expansion_one
  | cons i s hi ih =>
    have := (h i (Finset.mem_cons_self i s)).mul
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))
    simp only [Finset.prod_cons, Finset.card_cons]
    convert this using 2
    ring

private lemma map_det_fiber_of_equiv {t : ZMod p} (φ φ' : Matrix (Fin 2) (Fin 2) (ZMod p) →
    Matrix (Fin 2) (Fin 2) (ZMod p)) (h₁ : ∀ ψ, φ' (φ ψ) = ψ) (h₂ : ∀ ψ, φ (φ' ψ) = ψ)
    (hd : ∀ ψ, (φ ψ).det = ψ.det) (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    ((Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t).val.map
      fun ψ => F (φ ψ)) =
    (Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t).val.map F := by
  set S := Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t
  let e : Matrix (Fin 2) (Fin 2) (ZMod p) ≃ Matrix (Fin 2) (Fin 2) (ZMod p) := ⟨φ, φ', h₁, h₂⟩
  have hS : S.map e.toEmbedding = S := by
    ext ψ
    rw [Finset.mem_map_equiv]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have := hd (φ' ψ)
    rw [h₂] at this
    change (φ' ψ).det = t ↔ ψ.det = t
    rw [this]
  calc S.val.map (fun ψ => F (φ ψ)) = (S.val.map e).map F := by rw [Multiset.map_map]; rfl
    _ = (S.map e.toEmbedding).val.map F := by rw [Finset.map_val]; rfl
    _ = S.val.map F := by rw [hS]

private lemma modular_reduction_mul_inv (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  have h : (g : Matrix (Fin 2) (Fin 2) ℤ) * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have := congrArg (Int.castRingHom (ZMod p)).mapMatrix h
  rw [map_mul, map_one] at this
  exact this

private lemma det_sl_map_mod_eq_one (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
    ← RingHom.map_det, g.2, map_one]

theorem ModularExpansionData.esymm_eq_bivariate_j_polynomial (hTwoBound : TwoVariableQExpansionPolynomialInJ) {p : ℕ} [Fact p.Prime] {t : ZMod p}
    {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ}
    (hL : ModularExpansionData t N A r b β n m R) (k : ℕ) :
    ∃ P : MvPolynomial (Fin 2) (cyclotomicIntegers p), P.degreeOf 0 ≤ k * A / p ∧
      P.degreeOf 1 ≤ k * A / p ∧ ∀ τ₁ τ₂ : ℍ,
        ((Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t).val.map
          fun ψ => R ψ τ₁ τ₂).esymm k =
        MvPolynomial.eval₂ (cyclotomicIntegers p).subtype ![modularJ τ₁, modularJ τ₂] P := by
  set S := Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t
  have hmem : ∀ ψ ∈ S.val, ψ.det = t := fun ψ hψ => (Finset.mem_filter.1 (Finset.mem_def.2 hψ)).2
  have hFirstAux3 : ∀ (γ : SL(2, ℤ)) (τ σ : ℍ), (S.val.map fun ψ => R ψ (γ • τ) σ).esymm k =
      (S.val.map fun ψ => R ψ τ σ).esymm k := by
    intro γ τ σ
    have hc : (S.val.map fun ψ => R ψ (γ • τ) σ) =
        S.val.map fun ψ => R (ψ * γ.1.map ((↑) : ℤ → ZMod p)) τ σ :=
      Multiset.map_congr rfl fun ψ hψ => (hL.center_equivariant ψ γ γ τ σ (hmem ψ hψ)).2
    rw [hc]
    rw [map_det_fiber_of_equiv (fun ψ => ψ * γ.1.map ((↑) : ℤ → ZMod p))
      (fun ψ => ψ * (γ⁻¹).1.map ((↑) : ℤ → ZMod p))
      (fun ψ => by
        rw [Matrix.mul_assoc, modular_reduction_mul_inv, Matrix.mul_one])
      (fun ψ => by
        rw [Matrix.mul_assoc]
        simpa [Matrix.mul_one] using congrArg (ψ * ·) (modular_reduction_mul_inv (p := p) γ⁻¹))
      (fun ψ => by rw [Matrix.det_mul, det_sl_map_mod_eq_one, mul_one]) (fun ψ => R ψ τ σ)]
  have hSecondAux3 : ∀ (γ : SL(2, ℤ)) (τ σ : ℍ), (S.val.map fun ψ => R ψ τ (γ • σ)).esymm k =
      (S.val.map fun ψ => R ψ τ σ).esymm k := by
    intro γ τ σ
    have hl : ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p),
        γ.1.map ((↑) : ℤ → ZMod p) * ((γ⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) = ψ := fun ψ => by
      rw [← Matrix.mul_assoc, modular_reduction_mul_inv, Matrix.one_mul]
    have hl' : ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p),
        (γ⁻¹).1.map ((↑) : ℤ → ZMod p) * (γ.1.map ((↑) : ℤ → ZMod p) * ψ) = ψ := fun ψ => by
      rw [← Matrix.mul_assoc]
      simpa [Matrix.one_mul] using congrArg (· * ψ) (modular_reduction_mul_inv (p := p) γ⁻¹)
    have hc : (S.val.map fun ψ => R ψ τ (γ • σ)) =
        S.val.map fun ψ => R ((γ⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ) τ σ := by
      refine Multiset.map_congr rfl fun ψ hψ => ?_
      have hd : ((γ⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
        rw [Matrix.det_mul, det_sl_map_mod_eq_one, one_mul, hmem ψ hψ]
      have := (hL.center_equivariant _ γ γ τ σ hd).1
      rwa [hl] at this
    rw [hc]
    rw [map_det_fiber_of_equiv (fun ψ => (γ⁻¹).1.map ((↑) : ℤ → ZMod p) * ψ)
      (fun ψ => γ.1.map ((↑) : ℤ → ZMod p) * ψ) hl hl'
      (fun ψ => by rw [Matrix.det_mul, det_sl_map_mod_eq_one, one_mul]) (fun ψ => R ψ τ σ)]
  have hExp : HasIntegralDoubleQExpansion p (k * A) fun τ₁ τ₂ => (S.val.map fun ψ => R ψ τ₁ τ₂).esymm k := by
    simp only [Finset.esymm_map_val]
    refine HasIntegralDoubleQExpansion.finset_sum8 _ _ _ fun u hu => ?_
    obtain ⟨hus, hQuot2⟩ := Finset.mem_powersetCard.1 hu
    rw [← hQuot2]
    refine HasIntegralDoubleQExpansion.finset_prod7 u (fun ψ => R ψ) A fun ψ hψ => ?_
    exact hL.exists_integral_double_q_expansion ψ (Finset.mem_filter.1 (hus hψ)).2
  obtain ⟨c, hc⟩ := hExp
  obtain ⟨P, hP₀, hP₁, -, hP⟩ := hTwoBound (cyclotomicIntegers p) ⊤ p (k * A) (k * A)
    (fun i j => c (i, j)) (fun τ₁ τ₂ => (S.val.map fun ψ => R ψ τ₁ τ₂).esymm k)
    (Fact.out : p.Prime).pos hFirstAux3 hSecondAux3 (fun _ _ => Submodule.mem_top) fun τ σ => (hc τ σ).2
  exact ⟨P, hP₀, hP₁, fun τ₁ τ₂ => hP τ₁ τ₂⟩

end ArithmeticResults
